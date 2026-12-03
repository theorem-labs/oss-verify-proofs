(*                      (             ): the twenty checksum calls of AU arm 26 as ONE machine lemma [au26_calls]:
   from the null adler32 call au26_b2 hands over (pc adler32, ra +0x2254) to the note-1 call au26_c20 hands over (pc dsl_note,
   ra +0x2438), over my walk pieces (segAU/AU_A26_walk.v) and the twelve contracts of CKA : ck_callA_r2 (sites/au/CkCallA_r2.v),
   in the footprint model (LibA StepF's call tactic: evtF_cut + post_call / transport_after_call). The r2 UBSan twin is my
   seg/U_A26_walk2.v u26_calls. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkMultmodp CkXt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import CkCallA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require Import AU_A26_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** every byte list read as numbers is a list of bytes (cks's [bytes]);     copy of          's                  
    bytes_map_unsignedU26 *)
Lemma bytes_map_unsignedA26 : forall (l : list byte), bytes (map bv_unsigned l).
Proof.
  intros l. unfold bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

(** the two crc combines are 32-bit values (cks: multmodp_range, CkXt.lxor_bound32), for au26_c20's word ranges *)
Lemma crc32_combine_op_range26 : forall c1 c2 op, 0 <= c1 -> 0 <= c2 -> 0 <= crc32_combine_op c1 c2 op < 2 ^ 32.
Proof.
  intros c1 c2 op H1 H2. unfold crc32_combine_op. destruct (op =? 0); [lia|].
  assert (HM : forall c, 0 <= Z.land c M32 < 2 ^ 32).
  { intros c. replace M32 with (Z.ones 32) by reflexivity. rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  change (2 ^ 32) with 4294967296. apply lxor_bound32.
  - change 4294967296 with (2 ^ 32). apply multmodp_range. apply HM.
  - change 4294967296 with (2 ^ 32). apply HM.
Qed.
Lemma crc32_combine_range26 : forall c1 c2 len, 0 <= c1 -> 0 <= c2 -> 0 <= crc32_combine c1 c2 len < 2 ^ 32.
Proof. intros c1 c2 len H1 H2. unfold crc32_combine, crc32_combine64. apply crc32_combine_op_range26; lia. Qed.

(** a fact kept about the arm's FIRST memory: the call transport (Lib/Tac.v transport_after_call) matches u8ro / rw_cells
    syntactically and drops what it cannot place; wrapped, the fact stays as it is and is carried once, by the accumulated munch,
    where it is used *)
Definition keep26 (P : Prop) : Prop := P.

(** the sc_in block's shadow length as a literal (an 8-aligned 8192-byte block: 1024 shadow bytes), so the call transport can
    size it *)
Lemma nshz_8192 : forall D, 0 <= D -> D mod 8 = 0 -> nshz D 8192 = 1024%nat.
Proof.
  intros D D0 D8. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((D + 8192 - 1) / 8 - D / 8 + 1) with 1024 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

(** a call's buffer facts (CkCallA_r2.ck_shA) for any piece [D', D' + len) of the sc_in block [D, D + 8192): the block's
    zero shadow (an allocated payload) narrowed by ShadowKitA.shz0_sub, made shz by ShadowA.shz0_shz *)
Lemma ck_sh_of26 : forall RNG (m : mem) D D' len,
  0 <= D -> D mod 8 = 0 -> D <= D' -> D' + len <= D + 8192 -> D + 8192 <= 2 ^ 60 -> 0 <= len ->
  LibA.ExecF.rng RNG D 8192 -> LibA.ExecF.rng RNG (shadow_of D) 1024 ->
  u8ro psegs m (shadow_of D) (repeat (Z_to_bv 8 0) 1024) ->
  ck_shA RNG m D' len.
Proof.
  intros RNG m D D' len D0 D8 DD DE DT L0 RD RS SZ.
  rewrite <- (nshz_8192 D D0 D8) in SZ.
  split; [eapply LibA.ExecF.rng_sub; [exact RD| lia| lia]|].
  intros L1. split.
  - apply (ShadowA.shz0_shz psegs m D' len); [lia| lia|].
    apply (ShadowKitA.shz0_sub psegs m D 8192 D' len); [lia| lia| lia| lia| lia| exact SZ].
  - eapply LibA.ExecF.rng_sub; [exact RS| |].
    + unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    + unfold nshz, shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Section CallsAU26.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA SCI D flo : Z) (staged : list byte) (n cut : Z).
  Hypothesis CKA : ck_callA_r2.

  #[local] Notation bsA := (map bv_unsigned staged).
  #[local] Notation vAd := (adler32_z_model 1 bsA).

  #[local] Notation bs1 := (map bv_unsigned (firstn (Z.to_nat cut) staged)).
  #[local] Notation bs2 := (map bv_unsigned (skipn (Z.to_nat cut) staged)).
  #[local] Notation vC := (crc32_z_model D 0 bsA).
  #[local] Notation vA1 := (adler32_z_model 1 bs1).
  #[local] Notation vA2 := (adler32_z_model 1 bs2).
  #[local] Notation vC1 := (crc32_z_model D 0 bs1).
  #[local] Notation vC2 := (crc32_z_model (D + cut) 0 bs2).
  #[local] Notation vAC := (adler32_combine_model vA1 vA2 (n - cut)).
  #[local] Notation vCC := (crc32_combine vC1 vC2 (n - cut)).
  #[local] Notation vGN := (crc32_combine_gen (n - cut)).
  #[local] Notation vCG := (crc32_combine_op vC1 vC2 vGN).

  (** the twenty checksum calls, au26_b2's hand-over to au26_c20's (the note-1 call) *)
  Lemma au26_calls : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (w168 w160 w152 w144 w232 w136 w112 w120 w128 : word)
      (x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au26_ctx RNG SP SCI D -> Z.of_nat (length staged) = n -> n <= 8192 -> 0 <= cut <= n ->
    HIGHMEM_LO <= flo -> flo + 176 <= SP -> SP + 480 <= 2^47 -> D + 8192 <= flo -> SCI + 1200 <= flo ->
    D mod 8 = 0 -> shadow_of D + 1024 <= flo -> AddrAU.img_hi <= flo ->
    stk psegs m flo SP -> mem_inv psegs m -> shbase_ok psegs m -> ck_tabsA m -> ck_rngA RNG flo SP ->
    LibA.ExecF.rng RNG D 8192 -> LibA.ExecF.rng RNG (shadow_of D) 1024 -> shz0 psegs m D 8192 ->
    rw_cells psegs m (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m (SCI + 1192) [C8 (wz D)] -> bytes_at psegs m D staged ->
    rw_cells psegs m (SP + 168) [C8 w168] -> rw_cells psegs m (SP + 160) [C8 w160] -> rw_cells psegs m (SP + 152) [C8 w152] ->
    rw_cells psegs m (SP + 144) [C8 w144] -> rw_cells psegs m (SP + 232) [C8 w232] -> rw_cells psegs m (SP + 136) [C8 w136] ->
    rw_cells psegs m (SP + 112) [C8 w112] -> rw_cells psegs m (SP + 120) [C8 w120] -> rw_cells psegs m (SP + 128) [C8 w128] ->
    (forall (m' : mem) (y5 y6 y7 y17 y28 y29 y30 y31 : word),
       munch [(flo, SP); (SP + 112, SP + 176); (SP + 232, SP + 240)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' flo SP -> shbase_ok psegs m' ->
       rw_cells psegs m' (SP + 440) [C8 (wz SCI)] -> rw_cells psegs m' (SCI + 1192) [C8 (wz D)] -> bytes_at psegs m' D staged ->
       rw_cells psegs m' (SP + 168) [C8 (wz vAd)] -> rw_cells psegs m' (SP + 160) [C8 (wz vAd)] ->
       rw_cells psegs m' (SP + 152) [C8 (wz vC)] -> rw_cells psegs m' (SP + 144) [C8 (wz vC)] ->
       rw_cells psegs m' (SP + 232) [C8 (wz vA1)] -> rw_cells psegs m' (SP + 136) [C8 (wz vA2)] ->
       rw_cells psegs m' (SP + 112) [C8 (wz n)] -> rw_cells psegs m' (SP + 120) [C8 (wz cut)] -> rw_cells psegs m' (SP + 128) [C8 (wz vGN)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_RET_N1) (wz SP) x3 x4 y5 y6 y7 x8 (wz SP) (wz vA) (wz AU26_FMT1) (wz n) (wz cut)
                                 (wz vAd) (wz vC) (wz (Z.b2z ((vAd =? vAC) && (vC =? vCC) && (vC =? vCG))%bool)) y17
                                 (wz vC) (wz vAC) (wz vCC) (wz vAd) (wz vC1) x23 (wz vC2) (wz vCG) (wz vA) x27 y28 y29 y30 y31)
                            F (wz AddrAU.f_dsl_note) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU26_R1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 (wz cut) (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_adler32) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG m w168 w160 w152 w144 w232 w136 w112 w120 w128
           x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x27 x28 x29 x30 x31
           CTX LEN NB CUT HL FLO SPH DLO SCLO D8 SHLO IMG ST MI SB TB CR RD RDS SZ S440 SCC BY
           S168 S160 S152 S144 S232 S136 S112 S120 S128 KF.
    pose proof CTX as (SP0 & SPB & SCI0 & SCIB & DR & DB & RS & RSC).
    destruct SB as [SB1 SB2]. unfold shz0 in SZ. rewrite (nshz_8192 D ltac:(lia) D8) in SZ.
    assert (SZ0 : keep26 (u8ro psegs m (shadow_of D) (repeat (Z_to_bv 8 0) 1024))) by exact SZ. clear SZ.
    destruct TB as (TB1 & TB2 & TB3). unfold shz0 in TB1, TB2, TB3.
    assert (TK1 : keep26 (u8ro psegs m (shadow_of AddrAU.d_crc_table) (repeat (Z_to_bv 8 0) (nshz AddrAU.d_crc_table 1024)))) by exact TB1.
    assert (TK2 : keep26 (u8ro psegs m (shadow_of AddrAU.d_crc_braid_table) (repeat (Z_to_bv 8 0) (nshz AddrAU.d_crc_braid_table 4096)))) by exact TB2.
    assert (TK3 : keep26 (u8ro psegs m (shadow_of AddrAU.d_x2n_table) (repeat (Z_to_bv 8 0) (nshz AddrAU.d_x2n_table 128)))) by exact TB3.
    clear TB1 TB2 TB3.
    assert (TL1 : shadow_of AddrAU.d_crc_table + Z.of_nat (nshz AddrAU.d_crc_table 1024) <= HIGHMEM_LO) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (TL2 : shadow_of AddrAU.d_crc_braid_table + Z.of_nat (nshz AddrAU.d_crc_braid_table 4096) <= HIGHMEM_LO) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (TL3 : shadow_of AddrAU.d_x2n_table + Z.of_nat (nshz AddrAU.d_x2n_table 128) <= HIGHMEM_LO) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (munch_refl [(flo, SP); (SP + 112, SP + 176); (SP + 232, SP + 240)] m) as MU0.
    pose proof (wmono_refl psegs m) as WM0.
    assert (G1 : A_SHGOT + 8 <= AddrAU.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (G2 : A_SHVAR + 8 <= AddrAU.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    (* the halves of the staged bytes *)
    assert (BYS : forall mx, bytes_at psegs mx D staged ->
              bytes_at psegs mx D (firstn (Z.to_nat cut) staged) /\ bytes_at psegs mx (D + cut) (skipn (Z.to_nat cut) staged)).
    { intros mx B. rewrite <- (firstn_skipn (Z.to_nat cut) staged) in B. apply (proj1 (bytes_at_app _ _ _ _ _)) in B. destruct B as [B1 B2].
      rewrite length_firstn in B2. replace (Z.of_nat (Nat.min (Z.to_nat cut) (length staged))) with cut in B2 by lia.
      split; [exact B1| exact B2]. }
    assert (L1 : Z.of_nat (length (firstn (Z.to_nat cut) staged)) = cut) by (rewrite length_firstn; lia).
    assert (L2 : Z.of_nat (length (skipn (Z.to_nat cut) staged)) = n - cut) by (rewrite length_skipn; lia).
    (* the values' ranges *)
    assert (RvA : 0 <= vAd < 2 ^ 32) by (apply adler32_z_model_range; apply bytes_map_unsignedA26).
    assert (RvC : 0 <= vC < 2 ^ 32) by (apply crc32_z_model_range; apply bytes_map_unsignedA26).
    assert (RvA1 : 0 <= vA1 < 2 ^ 32) by (apply adler32_z_model_range; apply bytes_map_unsignedA26).
    assert (RvA2 : 0 <= vA2 < 2 ^ 32) by (apply adler32_z_model_range; apply bytes_map_unsignedA26).
    assert (RvC1 : 0 <= vC1 < 2 ^ 32) by (apply crc32_z_model_range; apply bytes_map_unsignedA26).
    assert (RvC2 : 0 <= vC2 < 2 ^ 32) by (apply crc32_z_model_range; apply bytes_map_unsignedA26).
    assert (RvAC : 0 <= vAC < 2 ^ 32).
    { apply adler32_combine_model_range; apply adler32_z_model_ok; first [exact adler_ok_1 | apply bytes_map_unsignedA26]. }
    assert (Rg : 0 <= vGN < 2^32 /\ vGN mod 2^32 <> 0).
    { unfold crc32_combine_gen, crc32_combine_gen64. replace (n - cut <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [apply x2nmodp_range_any|]. apply x2nmodp_nz_mod; [lia|]. change (2 ^ (32 - 3)) with 536870912. lia. }
    destruct Rg as [Rg Gnz].
    assert (RvCC : 0 <= vCC < 2 ^ 32) by (apply crc32_combine_range26; lia).
    assert (RvCG : 0 <= vCG < 2 ^ 32) by (apply crc32_combine_op_range26; lia).
    Local Ltac kept_now K MU0 :=
      lazymatch goal with
      | |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
          lazymatch type of K with keep26 (u8ro ?sg ?m0 ?A ?xs) =>
            let H := fresh "Kc" in
            assert (H : u8ro sg mc A xs)
              by (eapply (u8ro_transport sg _ m0 mc A xs); [exact K | exact MU0 | cbn [disjoint_from]; rewrite repeat_length; lia])
          end
      end.
    Local Ltac tabs_now TK1 TK2 TK3 MU0 :=
      kept_now TK1 MU0; kept_now TK2 MU0; kept_now TK3 MU0.
    (* after a call / a store: the stack / mem_inv facts are used BY TYPE (eassumption) below; nothing to rename *)
    Local Ltac aftc := idtac.
    Local Ltac stp :=
      let m1 := fresh "m" in let MU := fresh "MUs" in let WM := fresh "WMs" in let MI1 := fresh "MIs" in let S := fresh "Snew" in
      intros m1 MU WM MI1 S;
      lazymatch type of MU with munch _ ?mm _ =>
        transport_after_call psegs mm m1 MU WM; clear MU WM;
        try match goal with H : mem_inv psegs mm |- _ => clear H end
      end; try rename MI1 into MI; aftc.
    (* the second half of StepF's `call`: post_call with the pre-call memory read off the continuation (ck_postA's last
       argument), as its own sentence *)
    Local Ltac post_call26 :=
      lazymatch goal with
      | |- forall _, ck_postA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?mm _ -> _ => post_call psegs mm
      end.
    Local Ltac pc26_a :=
      let ms' := fresh "ms'" in let PO := fresh "POST" in
      intros ms' PO; destruct_exs PO;
      let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
      destruct PO as [E [MUc [WMc PO]]];
      first [ destruct PO as [MIc PO] | rename PO into MIc ];
      subst ms'.
    Local Ltac pc26_b :=
      lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with HM : munch _ ?mm mc, HW : wmono _ ?mm mc |- _ =>
          (* facts the transport would only drop after a failing slia: the old stack fact (the call's post gives the new one),
             the per-call shadow copies, the staged halves *)
          (repeat match goal with H : stk psegs mm _ _ |- _ => clear H end);
          (repeat match goal with H : u8ro psegs mm _ _ |- _ => clear H end);
          (repeat match goal with
                  | H : bytes_at psegs mm _ (firstn _ _) |- _ => clear H
                  | H : bytes_at psegs mm _ (skipn _ _) |- _ => clear H
                  end);
          (repeat match goal with H : rw_cells psegs mm (SP + _) _ |- _ => revert H end);
          transport_after_call psegs mm mc HM HW;
          intros
        end
      end.
    Local Ltac pc26_c :=
      lazymatch goal with |- LibA.ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with HM : munch _ ?mm mc, HW : wmono _ ?mm mc |- _ =>
          transport_after_call psegs mm mc HM HW; clear HM HW;
          try match goal with H : mem_inv psegs mm |- _ => clear H end;
          try clear mm
        end
      end.
    Local Ltac tabsg := split; [unfold shz0; assumption| split; unfold shz0; assumption].
    (* 1: adler32(0, NULL, 0) -> 1 *)
    eapply evtF_cut; [eapply ((cka_adler32_null CKA) RNG F fc (wz AU26_R1) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (* 2: au26_c1 ; adler32(1, sc_in, n) -> vAd *)
    eapply (au26_c1 F fc SP vA SCI D _ RNG _ n 1); [exact CTX | lia | eassumption | exact S440 | exact SCC |].
    kept_now SZ0 MU0.
    eapply evtF_cut; [eapply ((cka_adler32 CKA) RNG F fc (wz AU26_R2) SP 1 D n n flo staged); [exact BY | exact LEN | lia | lia | lia | lia | apply Z.mod_small; lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2]
      | eapply (ck_sh_of26 RNG _ D D n); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact Kc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc. aftc.
    (* R2: slot 168 := vAd ; 3: adler32_z(0, NULL, 0) -> 1 *)
    eapply (au26_st0 F fc SP vA SCI D _ RNG _ AU26_R2 AU26_R3 AddrAU.f_adler32_z 168 vAd w168);
      [left; reflexivity | exact CTX | lia | eassumption | exact S168 |].
    stp. rename Snew into S168.
    eapply evtF_cut; [eapply ((cka_adler32_z_null CKA) RNG F fc (wz AU26_R3) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (* R3: 4: adler32_z(1, sc_in, n) -> vAd *)
    eapply (au26_ld F fc SP vA SCI D _ RNG _ AU26_R3 AU26_R4 AddrAU.f_adler32_z n 1);
      [left; reflexivity | exact CTX | eassumption | exact SCC |].
    kept_now SZ0 MU0.
    eapply evtF_cut; [eapply ((cka_adler32_z CKA) RNG F fc (wz AU26_R4) SP 1 D n flo staged); [exact BY | exact LEN | lia | lia | lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2]
      | eapply (ck_sh_of26 RNG _ D D n); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact Kc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc. aftc.
    (* R4: slot 160 := vAd ; 5: crc32(0, NULL, 0) -> 0 *)
    eapply (au26_st0 F fc SP vA SCI D _ RNG _ AU26_R4 AU26_R5 AddrAU.f_crc32 160 vAd w160);
      [right; left; reflexivity | exact CTX | lia | eassumption | exact S160 |].
    stp. rename Snew into S160.
    eapply evtF_cut; [eapply ((cka_crc32_null CKA) RNG F fc (wz AU26_R5) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (* R5: 6: crc32(0, sc_in, n) -> vC *)
    eapply (au26_ld F fc SP vA SCI D _ RNG _ AU26_R5 AU26_R6 AddrAU.f_crc32 n 0);
      [right; left; reflexivity | exact CTX | eassumption | exact SCC |].
    kept_now SZ0 MU0. rename Kc into SZc. tabs_now TK1 TK2 TK3 MU0.
    eapply evtF_cut; [eapply ((cka_crc32 CKA) RNG F fc (wz AU26_R6) SP 0 D n n flo staged); [exact BY | exact LEN | lia | lia | lia | lia | apply Z.mod_small; lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | tabsg
      | eapply (ck_sh_of26 RNG _ D D n); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact SZc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear Kc0; try clear Kc1; try clear SZc. aftc.
    (* R6: slot 144 := vC ; 7: crc32_z(0, NULL, 0) -> 0 *)
    eapply (au26_st0 F fc SP vA SCI D _ RNG _ AU26_R6 AU26_R7 AddrAU.f_crc32_z 144 vC w144);
      [right; right; left; reflexivity | exact CTX | lia | eassumption | exact S144 |].
    stp. rename Snew into S144.
    eapply evtF_cut; [eapply ((cka_crc32_z_null CKA) RNG F fc (wz AU26_R7) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (* R7: 8: crc32_z(0, sc_in, n) -> vC *)
    eapply (au26_ld F fc SP vA SCI D _ RNG _ AU26_R7 AU26_R8 AddrAU.f_crc32_z n 0);
      [right; right; left; reflexivity | exact CTX | eassumption | exact SCC |].
    kept_now SZ0 MU0. rename Kc into SZc. tabs_now TK1 TK2 TK3 MU0.
    eapply evtF_cut; [eapply ((cka_crc32_z CKA) RNG F fc (wz AU26_R8) SP 0 D n flo staged); [exact BY | exact LEN | lia | lia | lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | tabsg
      | eapply (ck_sh_of26 RNG _ D D n); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact SZc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear Kc0; try clear Kc1; try clear SZc. aftc.
    (* R8: slot 152 := vC ; 9: adler32(0, NULL, 0) -> 1 *)
    eapply (au26_st0 F fc SP vA SCI D _ RNG _ AU26_R8 AU26_R9 AddrAU.f_adler32 152 vC w152);
      [right; right; right; left; reflexivity | exact CTX | lia | eassumption | exact S152 |].
    stp. rename Snew into S152.
    eapply evtF_cut; [eapply ((cka_adler32_null CKA) RNG F fc (wz AU26_R9) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (* R9: 10: adler32(1, sc_in, cut) -> vA1 *)
    eapply (au26_ld F fc SP vA SCI D _ RNG _ AU26_R9 AU26_R10 AddrAU.f_adler32 cut 1);
      [right; right; right; reflexivity | exact CTX | eassumption | exact SCC |].
    kept_now SZ0 MU0. destruct (BYS _ BY) as (BYa & BYb).
    eapply evtF_cut; [eapply ((cka_adler32 CKA) RNG F fc (wz AU26_R10) SP 1 D cut cut flo (firstn (Z.to_nat cut) staged)); [exact BYa | exact L1 | lia | lia | lia | lia | apply Z.mod_small; lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2]
      | eapply (ck_sh_of26 RNG _ D D cut); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact Kc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear BYa; try clear BYb. aftc.
    (*      slot 232 := vA1 ; 11: adler32(0, NULL, 0) -> 1 *)
    eapply (au26_st0 F fc SP vA SCI D _ RNG _ AU26_R10 AU26_R11 AddrAU.f_adler32 232 vA1 w232);
      [right; right; right; right; reflexivity | exact CTX | lia | eassumption | exact S232 |].
    stp. rename Snew into S232.
    eapply evtF_cut; [eapply ((cka_adler32_null CKA) RNG F fc (wz AU26_R11) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (*      g1: 12: adler32(1, sc_in + cut, n - cut) -> vA2 *)
    eapply (au26_g1 F fc SP vA SCI D _ RNG _ n cut 1); [exact CTX | lia | lia | eassumption | exact SCC |].
    intros y13.
    kept_now SZ0 MU0. destruct (BYS _ BY) as (BYa & BYb).
    eapply evtF_cut; [eapply ((cka_adler32 CKA) RNG F fc (wz AU26_R12) SP 1 (D + cut) (n - cut) (n - cut) flo (skipn (Z.to_nat cut) staged)); [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2]
      | eapply (ck_sh_of26 RNG _ D (D + cut) (n - cut)); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact Kc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear BYa; try clear BYb. aftc.
    (*      c12 ; 13: crc32(0, NULL, 0) -> 0 *)
    eapply (au26_c12 F fc SP vA).
    eapply evtF_cut; [eapply ((cka_crc32_null CKA) RNG F fc (wz AU26_R13) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (*      c13 ; 14: crc32(0, sc_in, cut) -> vC1 *)
    eapply (au26_c13 F fc SP vA SCI D); [exact CTX | eassumption | exact S440 | exact SCC |].
    kept_now SZ0 MU0. rename Kc into SZc. tabs_now TK1 TK2 TK3 MU0. destruct (BYS _ BY) as (BYa & BYb).
    eapply evtF_cut; [eapply ((cka_crc32 CKA) RNG F fc (wz AU26_R14) SP 0 D cut cut flo (firstn (Z.to_nat cut) staged)); [exact BYa | exact L1 | lia | lia | lia | lia | apply Z.mod_small; lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | tabsg
      | eapply (ck_sh_of26 RNG _ D D cut); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact SZc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear Kc0; try clear Kc1; try clear SZc; try clear BYa; try clear BYb. aftc.
    (*      c14 ; 15: crc32(0, NULL, 0) -> 0 *)
    eapply (au26_c14 F fc SP vA).
    eapply evtF_cut; [eapply ((cka_crc32_null CKA) RNG F fc (wz AU26_R15) SP flo); [eassumption | exact HL | lia | lia | eassumption | vm_compute; reflexivity | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (*      g2 ; 16: crc32(0, sc_in + cut, n - cut) -> vC2 *)
    eapply (au26_g2 F fc SP vA SCI D _ RNG _ n cut); [exact CTX | lia | lia | eassumption | exact SCC |].
    intros y13b.
    kept_now SZ0 MU0. rename Kc into SZc. tabs_now TK1 TK2 TK3 MU0. destruct (BYS _ BY) as (BYa & BYb).
    eapply evtF_cut; [eapply ((cka_crc32 CKA) RNG F fc (wz AU26_R16) SP 0 (D + cut) (n - cut) (n - cut) flo (skipn (Z.to_nat cut) staged)); [exact BYb | exact L2 | lia | lia | lia | lia | apply Z.mod_small; lia | eassumption | exact HL | lia | lia | left; lia
      | eassumption | vm_compute; reflexivity | split; [exact SB1| exact SB2] | tabsg
      | eapply (ck_sh_of26 RNG _ D (D + cut) (n - cut)); [lia| exact D8| lia| lia| lia| lia| exact RD| exact RDS| exact SZc] | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear Kc0; try clear Kc1; try clear SZc; try clear BYa; try clear BYb. aftc.
    (*      c16 ; slot 136 := vA2 ; 17: adler32_combine(vA1, vA2, n - cut) -> vAC *)
    eapply (au26_c16 F fc SP vA SCI D _ RNG _ vA1 vA2 w136); [exact CTX | lia | eassumption | exact S232 | exact S136 |].
    stp. rename Snew into S136.
    eapply evtF_cut; [eapply ((cka_adler32_combine CKA) RNG F fc (wz AU26_R17) SP vA1 vA2 (n - cut) flo); [lia | lia | lia | eassumption | vm_compute; reflexivity | lia | eassumption | exact IMG | lia | exact (proj1 CR)] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (*      c17 ; 18: crc32_combine(vC1, vC2, n - cut) -> vCC *)
    eapply (au26_c17 F fc SP vA).
    tabs_now TK1 TK2 TK3 MU0.
    eapply evtF_cut; [eapply ((cka_crc32_combine CKA) RNG F fc (wz AU26_R18) SP vC1 vC2 (n - cut) flo); [lia | lia | lia | eassumption | vm_compute; reflexivity | lia | eassumption | exact HL | lia | split; [exact SB1| exact SB2]
      | tabsg | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear Kc0; try clear Kc1. aftc.
    (*      c18 ; slots 112 := n, 120 := cut ; 19: crc32_combine_gen(n - cut) -> vGN *)
    eapply (au26_c18 F fc SP vA SCI D _ RNG _ n cut w112 w120); [exact CTX | lia | lia | eassumption | exact S112 | exact S120 |].
    intros m1 MUs WMs MIs S112n S120n.
    (* the stack fact by hand: the transport's slia does not close the two-interval window's disjointness *)
    assert (ST1 : stk psegs m1 flo SP)
      by (eapply stk_transport_disjoint; [eassumption | exact MUs | exact WMs | cbn [disjoint_from]; lia]).
    lazymatch type of MUs with munch _ ?mm _ =>
      transport_after_call psegs mm m1 MUs WMs; clear MUs WMs;
      try match goal with H : mem_inv psegs mm |- _ => clear H end
    end.
    try rename MIs into MI. try clear S112; try clear S120. rename S112n into S112. rename S120n into S120.
    tabs_now TK1 TK2 TK3 MU0.
    eapply evtF_cut; [eapply ((cka_crc32_combine_gen CKA) RNG F fc (wz AU26_R19) SP (n - cut) flo); [lia | eassumption | vm_compute; reflexivity | lia | eassumption | exact HL | lia | split; [exact SB1| exact SB2] | tabsg | exact CR] |].
    pc26_a. pc26_b.
    pc26_c.
    try clear Kc; try clear Kc0; try clear Kc1. aftc.
    (*      c19 ; slot 128 := vGN ; 20: crc32_combine_op(vC1, vC2, vGN) -> vCG *)
    eapply (au26_c19 F fc SP vA SCI D _ RNG _ vGN w128); [exact CTX | lia | eassumption | exact S128 |].
    stp. rename Snew into S128.
    eapply evtF_cut; [eapply ((cka_crc32_combine_op CKA) RNG F fc (wz AU26_R20) SP vC1 vC2 vGN flo); [lia | lia | lia | exact Gnz | eassumption | vm_compute; reflexivity | lia | eassumption | exact IMG | lia] |].
    pc26_a. pc26_b.
    pc26_c.
    aftc.
    (*      c20 ; the agree word ; note 1: the continuation *)
    eapply (au26_c20 F fc SP vA SCI D _ RNG _ n cut vAd vC vAC vCC vCG);
      [exact CTX | lia | lia | lia | lia | lia | eassumption | exact S168 | exact S160 | exact S152 | exact S144 | exact S112 | exact S120 |].
    eapply KF; try eassumption. split; [exact SB1| exact SB2].
  Qed.
End CallsAU26.
