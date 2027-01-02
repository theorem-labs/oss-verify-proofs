(*                      (             ,     ;            ,    ;            's YES to the Section       ): machine-level
   compositions for the AU arm-27 (OP_MUTATE) proof, D17b/DUAU/Tr2/Pf/AU_A27_mach.v.
   - au27_head: target_run+0x8d0 .. dsl_hget's call: dsl_flag(V), dsl_u8(V), `sd zero,504(s1)` (n := 0), dsl_hget(V, kind,
     &n); the flag and the byte by the AU sites dsl_flag_specA_r2 / dsl_u8_specA_r2 (Section hypotheses here, their placed
     proofs at the use), the walk pieces AU_A27_walkF.au27_e / au27_k / au27_h; Pf/AU_A14_proof.au14_head's pattern
     (         ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_flag_specA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A27_walkF AU_A27_lib AU_A05_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation MS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
#[local] Abbreviation seg_rom := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom.
Module W27 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_walkF.

Section Head.
  Context {rc : runConstT}.
  Hypothesis dsl_u8_specA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2.dsl_u8_specA_r2_stmt.
  Hypothesis dsl_flag_specA_r2 : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_flag_specA_r2.dsl_flag_specA_r2_stmt rc.

  (** THE HEAD (machine): +0x8d0 .. dsl_hget's call *)
  Lemma au27_head : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (F : bvmap 5 word) (fc : bv 32) (SP SB vA lo : Z) (v : vmc) (P : list byte) (m : mem) (w0 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) P -> Mem.mem_inv psegs m -> u8_pre vA v P -> flag_ok v ->
    stk psegs m lo SP -> lo + 64 <= SP -> ATOP <= lo -> (SP <= vA \/ vA + VSIZE <= SP - 64) ->
    mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAU.img_hi <= vA ->
    rng RNG lo (SP - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG vA VSIZE ->
    rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= SB -> SB + 536 <= 2^64 -> SP <= SB -> (vA + VSIZE <= SB + 504 \/ SB + 512 <= vA) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w0] ->
    rng RNG (SB + 504) 8 ->
    (forall (m1 m2 : mem) (z5 z13 z14 z15 z16 z17 : word),
       munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (SP - 64, SP)] m m1 -> wmono psegs m m1 -> Mem.mem_inv psegs m1 ->
       VAT psegs m1 vA (set_pc (flag_vmc v P) (u8_pc (flag_vmc v P))) -> u8ro psegs m1 (mv_prog v) P -> stk psegs m1 lo SP ->
       shbase_ok psegs m1 -> shz0 psegs m1 vA VSIZE -> shz psegs m1 (mv_prog v) (mv_prog_len v) ->
       munch [(SB + 504, SB + 512)] m1 m2 -> wmono psegs m1 m2 -> Mem.mem_inv psegs m2 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] ->
       evtF psegs RNG Q (MS (mkR (wz W27.P27_RET_HGET) (wz SP) x3 x4 z5 x6 x7 x8 (wz SB) (wz vA) (wz (1 + flag_val v P))
                               (wz (SB + 504)) z13 z14 z15 z16 z17
                               (wz (1 + flag_val v P)) x19 x20 (wz (u8_val (flag_vmc v P) P)) x22 x23 (wz (flag_val v P)) x25
                               (wz vA) x27 x28 x29 x30 x31)
                          F (wz AddrAU.f_dsl_hget) fc None m2 (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz W27.P27_ENTRY) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V PB MI PRE FOK ST LO64 ATL SEP PLO PLEN SHB SZV SZP AMV AMP IHV RST RIM RV RVS RP RPS
           SB0 SBB SPS SBV C504 R504 K.
    (* +0x8d0: dsl_flag(V) *)
    eapply (W27.au27_e F fc).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (dsl_flag_specA_r2 RNG SP vA v P lo m F fc); try eassumption; lia. }
    intros ms1 PO1.
    destruct PO1 as (y1 & y5 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1 & SHB1 & SZV1 & SZP1).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W27.P27_RET_FLAG)) with (wz W27.P27_RET_FLAG)
      by (apply bv_eq; vm_compute; reflexivity).
    assert (FB : flag_val v P = 0 \/ flag_val v P = 1).
    { unfold flag_val. replace (Z.land (flag_bits v P) 1) with (flag_bits v P mod 2).
      - pose proof (Z.mod_pos_bound (flag_bits v P) 2 ltac:(lia)). lia.
      - symmetry. apply (Z.land_ones (flag_bits v P) 1). lia. }
    (* +0x8d8: s8 := kf ; s2 := kind ; dsl_u8(V) *)
    eapply (W27.au27_k F fc _ RNG m1 vA (flag_val v P)); [exact FB|].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (dsl_u8_specA_r2 RNG SP vA (flag_vmc v P) P lo m1 F fc); try eassumption;
        try (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_lib.u8_pre_flagA; assumption); try lia. }
    intros ms2 PO2.
    destruct PO2 as (y1' & y11' & y12' & y13' & y14' & y15' & m1' & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & SHB2 & SZV2 & SZP2).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc (wz W27.P27_RET_U8A)) with (wz W27.P27_RET_U8A)
      by (apply bv_eq; vm_compute; reflexivity).
    assert (S1 : sub_fp [(vA + 16, vA + 24); (SP - 16, SP)] [(vA + 16, vA + 24); (vA + 576, vA + 584); (SP - 64, SP)]).
    { intros x Hx. cbn in Hx |- *. lia. }
    assert (MU12 : munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (SP - 64, SP)] m m1')
      by (eapply munch_trans; [exact MU1| eapply munch_weaken; [exact S1| exact MU2]]).
    assert (WM12 : wmono psegs m m1') by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (C504' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1' (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w0]).
    { eapply rw_cells_transport; [exact C504| exact MU12| exact WM12|].
      change (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w0])) with 8.
      cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
    (* +0x8ec: s5 := b ; n := 0 ; dsl_hget(V, kind, &n) *)
    eapply (W27.au27_h F fc _ RNG m1' SB vA (1 + flag_val v P) _ w0); [exact SB0| exact SBB| exact MI2| exact C504'| exact R504|].
    intros m2 MU3 WM3 MI3 C3.
    exact (K m1' m2 y5 y13' y14' y15' y16 y17 MU12 WM12 MI2 V2 PB2 ST2 SHB2 SZV2 SZP2 MU3 WM3 MI3 C3).
  Qed.
End Head.

Module L5 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A05_lib.

(** the windows the middle segment writes: the spill words, V's pc word and the stack below sp (five reads), len's two
    bytes, off *)
Definition W27mid (SB vA SP : Z) : list (Z * Z) :=
  [(SB + 160, SB + 168); (SB + 168, SB + 176); (SB + 360, SB + 368); (vA + 16, vA + 24); (SP - 16, SP);
   (SB + 152, SB + 160); (SB + 144, SB + 152); (SB + 232, SB + 240)].

(** each step's windows inside W27mid (outside the big proof: tauto there would search its whole context) *)
Lemma W27mid_sp : forall SB vA SP,
  sub_fp [(SB + 160, SB + 168); (SB + 168, SB + 176); (SB + 360, SB + 368)] (W27mid SB vA SP).
Proof. intros SB vA SP x Hx. unfold W27mid in Hx. cbn [outside] in Hx |- *. tauto. Qed.
Lemma W27mid_u8 : forall SB vA SP, sub_fp [(vA + 16, vA + 24); (SP - 16, SP)] (W27mid SB vA SP).
Proof. intros SB vA SP x Hx. unfold W27mid in Hx. cbn [outside] in Hx |- *. tauto. Qed.
Lemma W27mid_152 : forall SB vA SP, sub_fp [(SB + 152, SB + 160)] (W27mid SB vA SP).
Proof. intros SB vA SP x Hx. unfold W27mid in Hx. cbn [outside] in Hx |- *. tauto. Qed.
Lemma W27mid_144 : forall SB vA SP, sub_fp [(SB + 144, SB + 152)] (W27mid SB vA SP).
Proof. intros SB vA SP x Hx. unfold W27mid in Hx. cbn [outside] in Hx |- *. tauto. Qed.
Lemma W27mid_232 : forall SB vA SP, sub_fp [(SB + 232, SB + 240)] (W27mid SB vA SP).
Proof. intros SB vA SP x Hx. unfold W27mid in Hx. cbn [outside] in Hx |- *. tauto. Qed.

Section Mid.
  Context {rc : runConstT}.

  #[local] Ltac sz8 := rewrite (fun w => eq_refl : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) = 8).
  #[local] Ltac trc C MU WM :=
    eapply rw_cells_transport; [exact C| exact MU| exact WM|]; sz8; cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia.
  #[local] Ltac wk L MU := eapply munch_weaken; [apply L| exact MU].

  (** THE MIDDLE (machine): +0x920 (the spill) .. dsl_zalloc's call, or the skip on the 64 KiB guard *)
  Lemma au27_mid : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
      (F : bvmap 5 word) (fc : bv 32) (SP SB vA lo prog plen n b : Z) (v : vmc) (P : list byte) (m : mem)
      (w144 w152 w160 w168 w232 w360 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    mv_prog v = prog -> mv_prog_len v = plen ->
    VAT psegs m vA v -> u8ro psegs m prog P -> Mem.mem_inv psegs m -> u8_pre vA v P -> stk psegs m lo SP ->
    lo + 16 <= SP -> ATOP <= lo -> vA + VSIZE <= lo -> prog + plen <= lo -> 0 < plen ->
    shbase_ok psegs m -> shz0 psegs m vA VSIZE -> shz psegs m prog plen ->
    amem_rng vA VSIZE -> amem_rng prog plen -> AddrAU.img_hi <= vA ->
    rng RNG lo (SP - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG prog plen -> rng RNG (shadow_of prog) (Z.of_nat (nshz prog plen)) ->
    0 <= SB -> SB + 536 <= 2^64 -> SP <= SB ->
    0 < n < 2^64 -> 0 <= b < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w144] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w152] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 160) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w160] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 168) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w168] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (SB + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w360] ->
    rng RNG (SB + 144) 32 -> rng RNG (SB + 232) 8 -> rng RNG (SB + 360) 8 -> rng RNG (SB + 504) 8 ->
    (* the two exits: the six values read are V's bytes at the cursors u5_vsA v 0 .. 4 *)
    let olo := u8_val (L5.u5_vsA v 0) P in let ohi := u8_val (L5.u5_vsA v 1) P in
    let llo := u8_val (L5.u5_vsA v 2) P in let lhi := u8_val (L5.u5_vsA v 3) P in let mb := u8_val (L5.u5_vsA v 4) P in
    let md := b mod 3 in let off := (olo + 256 * ohi) mod n in
    let newn := if md =? 1 then (if off =? 0 then 1 else off) else n in
    (forall (m' : mem) (z1 z12 z13 z14 z15 : word),
       munch (W27mid SB vA SP) m m' -> wmono psegs m m' -> Mem.mem_inv psegs m' ->
       VAT psegs m' vA (L5.u5_vsA v 5) -> u8ro psegs m' prog P -> stk psegs m' lo SP ->
       shbase_ok psegs m' -> shz0 psegs m' vA VSIZE -> shz psegs m' prog plen ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz lhi)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz llo)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 160) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x24] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 168) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz off)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 360) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x22] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)] ->
       (md <> 1 -> 65536 < n ->
        evtF psegs RNG Q (MS (mkR z1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SB) (wz 65536) (wz 1) z12 z13 z14 z15 x16 x17
                                (wz n) x19 x20 (wz n) x22 x23 (wz md) (wz mb) (wz vA) x27 x28 x29 x30 x31)
                           F (wz W27.P27_SKIP) fc None m' (seg_rom psegs)))
       /\ ((md = 1 \/ n <= 65536) ->
        evtF psegs RNG Q (MS (mkR (wz W27.P27_RET_ZA) (wz SP) x3 x4 x5 x6 x7 x8 (wz SB) (wz vA) (wz newn) z12 z13 z14 z15 x16 x17
                                (wz n) x19 x20 (wz newn) x22 x23 (wz md) (wz mb) (wz vA) x27 x28 x29 x30 x31)
                           F (wz AddrAU.f_dsl_zalloc) fc None m' (seg_rom psegs)))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz b) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz W27.P27_SPILL) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG F fc SP SB vA lo prog plen n b v P m w144 w152 w160 w168 w232 w360
           x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31
           Hp Hl V0 PB0 MI0 PRE0 ST0 L1 L2 VLO PL P0 SHB0 SZV0 SZP0 RV RP VIM R1 R2 R3 R4 R5 R6
           SB0 SBB SPS NR BR C504 C144 C152 C160 C168 C232 C360 R144 R232 R360 R504.
    intros olo ohi llo lhi mb md off newn K.
    pose proof PRE0 as (_ & _ & _ & _ & LP & _). rewrite Hl in LP.
    assert (VP : SP <= vA \/ vA + VSIZE <= SP - 16) by (right; lia).
    assert (HPk : forall k, mv_prog (L5.u5_vsA v k) = prog)
      by (intros k; destruct (L5.u5_vsA_keep v k) as (_ & _ & _ & X & _); rewrite X; exact Hp).
    assert (HLk : forall k, mv_prog_len (L5.u5_vsA v k) = plen)
      by (intros k; destruct (L5.u5_vsA_keep v k) as (_ & _ & _ & _ & X); rewrite X; exact Hl).
    pose proof (fun k => L5.u5_preA vA v P k PRE0) as PREk.
    assert (RB : forall k, 0 <= u8_val (L5.u5_vsA v k) P < 256) by (intros k; apply u8_val_range).
    (* +0x920: the spill (kf, kind, op) *)
    eapply (W27.au27_sp F fc _ RNG m SB vA w160 w168 w360);
      [exact SB0| exact SBB| exact MI0| exact C160| exact C168| exact C360
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R144| lia| lia]| exact R360|].
    intros m1 MU1 WM1 MI1 S160 S168 S360.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_lib.u8f_munchA m m1 _ vA v P prog plen lo SP MU1 WM1
                ltac:(repeat constructor; cbn [fst]; lia) L2 ltac:(lia) ltac:(lia) PL P0 VIM LP RV RP V0 PB0 ST0 SHB0 SZV0 SZP0)
      as (V1 & PB1 & ST1 & SHB1 & SZV1 & SZP1).
    assert (D504_1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]) by trc C504 MU1 WM1.
    assert (D144_1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w144]) by trc C144 MU1 WM1.
    assert (D152_1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w152]) by trc C152 MU1 WM1.
    assert (D232_1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]) by trc C232 MU1 WM1.
    (* read 0: off's low byte *)
    eapply (L5.u8_contA _ RNG SP vA lo prog plen (L5.u5_vsA v 0) P m1 F fc);
      [exact (HPk 0%nat)| exact (HLk 0%nat)| exact V1| exact PB1| exact MI1| exact (PREk 0%nat)| exact ST1| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB1| exact SZV1| exact SZP1| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a1 c11 c12 c13 c14 c15 m2 MU2 WM2 MI2 V2 PB2 ST2 SHB2 SZV2 SZP2.
    change (set_pc (L5.u5_vsA v 0) (u8_pc (L5.u5_vsA v 0))) with (L5.u5_vsA v 1) in V2.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_U1) by (unfold W27.P27_RET_U1; cbn; lia).
    eapply (W27.au27_u1 F fc _ RNG m2 vA).
    (* read 1: off's high byte *)
    eapply (L5.u8_contA _ RNG SP vA lo prog plen (L5.u5_vsA v 1) P m2 F fc);
      [exact (HPk 1%nat)| exact (HLk 1%nat)| exact V2| exact PB2| exact MI2| exact (PREk 1%nat)| exact ST2| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB2| exact SZV2| exact SZP2| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a2 d11 d12 d13 d14 d15 m3 MU3 WM3 MI3 V3 PB3 ST3 SHB3 SZV3 SZP3.
    change (set_pc (L5.u5_vsA v 1) (u8_pc (L5.u5_vsA v 1))) with (L5.u5_vsA v 2) in V3.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_U2) by (unfold W27.P27_RET_U2; cbn; lia).
    assert (D504_2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]) by trc D504_1 MU2 WM2.
    assert (D504_3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]) by trc D504_2 MU3 WM3.
    (* +0x940: n <> 0 ; s6 := n ; s9 := off_hi ; read 2: len's low byte *)
    eapply (W27.au27_u2 F fc _ RNG m3 SB vA n); [exact SB0| exact SBB| exact NR| exact MI3| exact D504_3| exact R504|].
    eapply (L5.u8_contA _ RNG SP vA lo prog plen (L5.u5_vsA v 2) P m3 F fc);
      [exact (HPk 2%nat)| exact (HLk 2%nat)| exact V3| exact PB3| exact MI3| exact (PREk 2%nat)| exact ST3| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB3| exact SZV3| exact SZP3| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a3 e11 e12 e13 e14 e15 m4 MU4 WM4 MI4 V4 PB4 ST4 SHB4 SZV4 SZP4.
    change (set_pc (L5.u5_vsA v 2) (u8_pc (L5.u5_vsA v 2))) with (L5.u5_vsA v 3) in V4.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_U3) by (unfold W27.P27_RET_U3; cbn; lia).
    assert (D152_2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w152]) by trc D152_1 MU2 WM2.
    assert (D152_3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w152]) by trc D152_2 MU3 WM3.
    assert (D152_4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m4 (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w152]) by trc D152_3 MU4 WM4.
    (* +0x958: len_lo into SB + 152 ; read 3: len's high byte *)
    eapply (W27.au27_u3 F fc _ RNG m4 SB vA _ w152);
      [exact SB0| exact SBB| exact MI4| exact D152_4| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R144| lia| lia]|].
    intros m5 MU5 WM5 MI5 S152.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_lib.u8f_munchA m4 m5 _ vA (L5.u5_vsA v 3) P prog plen lo SP MU5 WM5
                ltac:(repeat constructor; cbn [fst]; lia) L2 ltac:(lia) ltac:(lia) PL P0 VIM LP RV RP V4 PB4 ST4 SHB4 SZV4 SZP4)
      as (V5 & PB5 & ST5 & SHB5 & SZV5 & SZP5).
    eapply (L5.u8_contA _ RNG SP vA lo prog plen (L5.u5_vsA v 3) P m5 F fc);
      [exact (HPk 3%nat)| exact (HLk 3%nat)| exact V5| exact PB5| exact MI5| exact (PREk 3%nat)| exact ST5| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB5| exact SZV5| exact SZP5| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a4 f11 f12 f13 f14 f15 m6 MU6 WM6 MI6 V6 PB6 ST6 SHB6 SZV6 SZP6.
    change (set_pc (L5.u5_vsA v 3) (u8_pc (L5.u5_vsA v 3))) with (L5.u5_vsA v 4) in V6.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_U4) by (unfold W27.P27_RET_U4; cbn; lia).
    assert (D504_4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m4 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]) by trc D504_3 MU4 WM4.
    assert (D504_5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m5 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]) by trc D504_4 MU5 WM5.
    assert (D504_6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m6 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]) by trc D504_5 MU6 WM6.
    assert (D144_2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w144]) by trc D144_1 MU2 WM2.
    assert (D144_3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w144]) by trc D144_2 MU3 WM3.
    assert (D144_4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m4 (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w144]) by trc D144_3 MU4 WM4.
    assert (D144_5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m5 (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w144]) by trc D144_4 MU5 WM5.
    assert (D144_6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m6 (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w144]) by trc D144_5 MU6 WM6.
    (* +0x964: n <> 0 ; len_hi into SB + 144 ; mode ; off ; read 4: the mask byte *)
    eapply (W27.au27_u4 F fc _ RNG m6 SB vA n b olo ohi _ w144);
      [exact SB0| exact SBB| exact NR| exact BR| exact (RB 0%nat)| exact (RB 1%nat)| exact MI6| exact D504_6| exact D144_6| exact R504
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R144| lia| lia]| exact R2|].
    intros m7 z11 z12 z13 MU7 WM7 MI7 S144.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_lib.u8f_munchA m6 m7 _ vA (L5.u5_vsA v 4) P prog plen lo SP MU7 WM7
                ltac:(repeat constructor; cbn [fst]; lia) L2 ltac:(lia) ltac:(lia) PL P0 VIM LP RV RP V6 PB6 ST6 SHB6 SZV6 SZP6)
      as (V7 & PB7 & ST7 & SHB7 & SZV7 & SZP7).
    eapply (L5.u8_contA _ RNG SP vA lo prog plen (L5.u5_vsA v 4) P m7 F fc);
      [exact (HPk 4%nat)| exact (HLk 4%nat)| exact V7| exact PB7| exact MI7| exact (PREk 4%nat)| exact ST7| exact L1| exact L2
      | exact VP| exact PL| exact P0| exact SHB7| exact SZV7| exact SZP7| exact RV| exact RP| exact VIM| exact R1| exact R2
      | exact R3| exact R4| exact R5| exact R6|].
    intros a5 g11 g12 g13 g14 g15 m8 MU8 WM8 MI8 V8 PB8 ST8 SHB8 SZV8 SZP8.
    change (set_pc (L5.u5_vsA v 4) (u8_pc (L5.u5_vsA v 4))) with (L5.u5_vsA v 5) in V8.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W27.P27_RET_U5) by (unfold W27.P27_RET_U5; cbn; lia).
    (* the cells at m8 *)
    assert (D232_8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m8 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]).
    { assert (X2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]) by trc D232_1 MU2 WM2.
      assert (X3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]) by trc X2 MU3 WM3.
      assert (X4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m4 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]) by trc X3 MU4 WM4.
      assert (X5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m5 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]) by trc X4 MU5 WM5.
      assert (X6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m6 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]) by trc X5 MU6 WM6.
      assert (X7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (SB + 232) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w232]) by trc X6 MU7 WM7.
      trc X7 MU8 WM8. }
    (* the cells stored at m1 (SB + 160 / 168 / 360), at m5 (152) and at m7 (144), carried to m8 *)
    assert (T : forall A w, SB <= A -> (A + 8 <= SB + 144 \/ SB + 152 <= A) -> (A + 8 <= SB + 152 \/ SB + 160 <= A) ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m1 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m8 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]).
    { intros A w H3 H4 H5 C.
      assert (X2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m2 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) by trc C MU2 WM2.
      assert (X3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) by trc X2 MU3 WM3.
      assert (X4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m4 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) by trc X3 MU4 WM4.
      assert (X5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m5 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) by trc X4 MU5 WM5.
      assert (X6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m6 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) by trc X5 MU6 WM6.
      assert (X7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w]) by trc X6 MU7 WM7.
      trc X7 MU8 WM8. }
    pose proof (T (SB + 360) x22 ltac:(lia) ltac:(lia) ltac:(lia) S360) as S360_8.
    pose proof (T (SB + 160) x24 ltac:(lia) ltac:(lia) ltac:(lia) S160) as S160_8.
    pose proof (T (SB + 168) x18 ltac:(lia) ltac:(lia) ltac:(lia) S168) as S168_8.
    clear T.
    assert (S152_8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m8 (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz llo)]).
    { assert (X6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m6 (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz llo)]) by trc S152 MU6 WM6.
      assert (X7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (SB + 152) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz llo)]) by trc X6 MU7 WM7.
      trc X7 MU8 WM8. }
    assert (S144_8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m8 (SB + 144) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz lhi)]) by trc S144 MU8 WM8.
    assert (D504_8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m8 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]).
    { assert (X7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (SB + 504) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz n)]) by trc D504_6 MU7 WM7.
      trc X7 MU8 WM8. }
    (* the memory facts m .. m8, composed once *)
    assert (MU18 : munch (W27mid SB vA SP) m m8)
      by (eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [eapply munch_trans;
            [eapply munch_trans; [eapply munch_trans; [wk W27mid_sp MU1| wk W27mid_u8 MU2]| wk W27mid_u8 MU3]| wk W27mid_u8 MU4]
            | wk W27mid_152 MU5]| wk W27mid_u8 MU6]| wk W27mid_144 MU7]| wk W27mid_u8 MU8]).
    assert (WM18 : wmono psegs m m8)
      by (eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans;
            [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]| exact WM4]| exact WM5]
            | exact WM6]| exact WM7]| exact WM8]).
    clear MU1 MU2 MU3 MU4 MU5 MU6 MU7 MU8 WM1 WM2 WM3 WM4 WM5 WM6 WM7 WM8.
    (* +0x9a4: s9 := mb ; off into SB + 232 ; the mode switch *)
    pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as MDR.
    pose proof (Z.mod_pos_bound (olo + 256 * ohi) n ltac:(lia)) as OFR.
    eapply (W27.au27_m F fc _ RNG m8 SB md off _ w232 x22);
      [exact SB0| exact SBB| unfold md; lia| unfold off; lia| exact MI8| exact D232_8| exact S360_8
      | exact R232| exact R360| |].
    (* the composed memory facts at the end, m9 *)
    all: intros MD m9 MU9 WM9 MI9 S232.
    all: destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A27_lib.u8f_munchA m8 m9 _ vA (L5.u5_vsA v 5) P prog plen lo SP MU9 WM9
                     ltac:(repeat constructor; cbn [fst]; lia) L2 ltac:(lia) ltac:(lia) PL P0 VIM LP RV RP V8 PB8 ST8 SHB8 SZV8 SZP8)
           as (V9 & PB9 & ST9 & SHB9 & SZV9 & SZP9).
    all: assert (MUA : munch (W27mid SB vA SP) m m9) by (eapply munch_trans; [exact MU18| wk W27mid_232 MU9]).
    all: assert (WMA : wmono psegs m m9) by (eapply wmono_trans; [exact WM18| exact WM9]).
    all: assert (E9 : forall A w, (A + 8 <= SB + 232 \/ SB + 240 <= A) ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m8 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w] ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 w])
           by (intros A w H C; trc C MU9 WM9).
    all: pose proof (K m9 a5 g12 g13 g14 g15 MUA WMA MI9 V9 PB9 ST9 SHB9 SZV9 SZP9
                       (E9 (SB + 144) _ ltac:(lia) S144_8) (E9 (SB + 152) _ ltac:(lia) S152_8)
                       (E9 (SB + 160) _ ltac:(lia) S160_8) (E9 (SB + 168) _ ltac:(lia) S168_8)
                       S232 (E9 (SB + 360) _ ltac:(lia) S360_8) (E9 (SB + 504) _ ltac:(lia) D504_8)) as (KS & KZ).
    - (* mode 1: newn = max(off, 1), dsl_zalloc *)
      eapply (W27.au27_z F fc _ RNG m9 vA).
      assert (EN : newn = (if off =? 0 then 1 else off)) by (unfold newn; rewrite MD; reflexivity).
      pose proof (KZ (or_introl MD)) as KK. rewrite EN in KK. exact KK.
    - (* else: the 64 KiB guard, then dsl_zalloc(n) *)
      eapply (W27.au27_n F fc _ RNG m9 SB n x22);
        [exact SB0| exact SBB| lia| exact MI9| exact (E9 (SB + 504) _ ltac:(lia) D504_8)| exact (E9 (SB + 360) _ ltac:(lia) S360_8)| exact R504| exact R360
        | intros NB; exact (KS MD NB)| intros NO].
      eapply (W27.au27_z F fc _ RNG m9 vA).
      assert (EN : newn = n) by (unfold newn; destruct (Z.eqb_spec md 1); [contradiction| reflexivity]).
      pose proof (KZ (or_intror NO)) as KK. rewrite EN in KK. exact KK.
  Qed.
End Mid.
