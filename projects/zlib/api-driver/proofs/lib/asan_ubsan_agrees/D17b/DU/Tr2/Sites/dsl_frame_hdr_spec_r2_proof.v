(*                        (api r2          UBSAN, pin             ubsan         , lps         ): the PROOF of the site
                                            (module D17b.DU.Tr2.Sites.dsl_frame_hdr_spec_r2, md5         ),        R3 step 4
   (claim sites/du/dsl_frame_hdr_spec_r2.TAKEN; the lead's word,    ). Module D17b.DU.Tr2.Sites.dsl_frame_hdr_spec_r2_proof.
   The r2 UBSan code walked (symbol + offset, read off the pin):
     dsl_frame_hdr+0x0 .. +0x90: add sp,-32 ; sd ra,24 ; sd s0,16 ; sd s1,8 ; sd s2,0 ; mv s0,a0 ; and a0,a0,7 ; bnez -> +0x94 (trap) ;
       ld a0 <- pc ; sd a0 -> op_off ; mv a0,s0 ; jal dsl_fetch (raw) ; mv s1,a0 ; mv a0,s0 ; jal dsl_fetch (lenb) ; li a1,255 ;
       bne a0,a1 -> +0x60 ; mv a0,s0 ; jal dsl_fetch (lo) ; mv s2,a0 ; mv a0,s0 ; jal dsl_fetch (hi) ; sllw a0,a0,8 ; or a0,a0,s2 ;
       +0x60 ld a1 <- prog_len ; ld a2 <- pc ; sub a3,a1,a2 ; bltu a3,a0 -> +0x74 ; add a1,a2,a0 ; +0x74 sd a1 -> frame_end ;
       mv a0,s1 ; ld ra ; ld s0 ; ld s1 ; ld s2 ; add sp,32 ; ret.
     dsl_fetch+0x0 .. +0x48 (a leaf): the 11-15 UBSan walk of w2 D17b/DU/Sp/U_fetch.v (dsl_fetch_spec, plain-tactic source), ported
       here as [dsl_fetch_walk] over the site's [hbyte_r2] (r2 code: the same instruction sequence as that walk's comments).
   The frame handling follows the 11-15 UBSan dsl_u32 walk (w2 D17b/DU/Sp/U_u32.v: carve_frame / release_frame). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_frame_hdr_spec_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_FETCH_r2 : Z := AddrU.f_dsl_fetch.

(** ** pure facts over the site's helpers (11-15 U_frame_hdr.v:45 hbyte_range) *)
Lemma hbyte_range : forall pl payload pc, 0 <= pc <= pl ->
  0 <= fst (hbyte_r2 pl payload pc) < 256 /\ pc <= snd (hbyte_r2 pl payload pc) <= pl.
Proof.
  intros pl payload pc H. unfold hbyte_r2. destruct (Z.ltb_spec pc pl); cbn [fst snd].
  - pose proof (zbyte_at_range payload pc). lia.
  - lia.
Qed.

(** [sllw a0,a0,8 ; or a0,a0,s2] on two bytes: the u16 length escape (the plain 11-15 P_frame_hdr.u16_of_bytes64, for sllw) *)
Lemma sllw8_or : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (bv_swrap 32 (Z.shiftl hi 8) mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite swrap32_small; [| change (2^31) with 2147483648; change (2^8) with 256; lia].
  rewrite Z.mod_small; [| change (2^8) with 256; lia].
  rewrite (lor_pow2 8 lo hi); [| lia| change (2^8) with 256; lia| lia].
  change (2^8) with 256. lia.
Qed.

Lemma fetch_pre_set_pc : forall vA v payload x, fetch_pre_r2 vA v payload -> mv_pc v <= x <= mv_prog_len v -> fetch_pre_r2 vA (set_pc v x) payload.
Proof.
  intros vA v payload x (WF & A2 & A3 & A4 & A5 & A6 & A7 & A8) Hx.
  pose proof (wf_prog_len v WF) as R. unfold zu64 in R.
  split; [destruct WF; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. unfold VSIZE in *. repeat split; try assumption; lia.
Qed.

Lemma fetch_pre_set_op_off : forall vA v payload x, fetch_pre_r2 vA v payload -> 0 <= x <= mv_pc v -> fetch_pre_r2 vA (set_op_off v x) payload.
Proof.
  intros vA v payload x (WF & A2 & A3 & A4 & A5 & A6 & A7 & A8) Hx.
  pose proof (wf_pc v WF) as R. unfold zu64 in R.
  split; [destruct WF; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. unfold VSIZE in *. repeat split; try assumption; lia.
Qed.

(** ** dsl_fetch (11-15 w2 D17b/DU/Sp/U_fetch.v dsl_fetch_spec, its result stated by [hbyte_r2]) *)
Definition dsl_fetch_post_r2 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (hbyte_r2 (mv_prog_len v) payload (mv_pc v)))) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_pc v (snd (hbyte_r2 (mv_prog_len v) payload (mv_pc v)))) /\ u8ro psegs m' (mv_prog v) payload.

Lemma dsl_fetch_walk : forall (vA : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre_r2 vA v payload ->
  evt psegs (dsl_fetch_post_r2 x1 x2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc vA v payload m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_FETCH_r2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros V PB MI (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rfe. pose proof (wf_prog v WF) as Rpg.
  unfold zu64 in Rpc, Rfe, Rpg.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  unfold U_DSL_FETCH_r2.
  (* and a1,a0,7 ; bnez -> trap *)
  zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
  (* ld prog_len ; ld pc ; bgeu pc,prog_len *)
  zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_prog_len v)) as [LT|GE].
  - br_f K1. clear K1.
    (* ld prog ; add pc+1 ; add prog+pc ; sd pc+1 *)
    zstep. zstep. zstep. zstep.
    (* bltu prog+pc, prog -> trap *)
    zstep. br_f K2. clear K2.
    (* snez ; seqz ; xor ; beqz -> trap *)
    zstep. zstep. zstep. rewrite (ptr_guard_xor (mv_prog v) (mv_prog v + mv_pc v)) by lia.
    zstep. br_f K3. clear K3.
    (* beqz prog -> trap *)
    zstep. br_f K4. clear K4.
    (* lbu a0,0(prog+pc) ; ret *)
    destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
    zstep. zstep.
    apply evt_done. unfold dsl_fetch_post_r2. do 4 eexists.
    unfold hbyte_r2. replace (mv_pc v <? mv_prog_len v) with true by (symmetry; apply Z.ltb_lt; exact LT). cbn [fst snd].
    split. { rewrite ZB. reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| exact PB].
    vat_close. exact V.
  - (* past the end: li a0,0 ; ret *)
    br_t K1. clear K1.
    zstep. zstep.
    apply evt_done. unfold dsl_fetch_post_r2. do 4 eexists.
    unfold hbyte_r2. replace (mv_pc v <? mv_prog_len v) with false by (symmetry; apply Z.ltb_ge; exact GE). cbn [fst snd].
    split. { reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| exact PB].
    vat_close. exact V.
Qed.

(** ** dsl_frame_hdr *)
Lemma dsl_frame_hdr_spec_r2_proof : dsl_frame_hdr_spec_r2_stmt.
Proof.
  unfold dsl_frame_hdr_spec_r2_stmt.
  intros until x31. intros V PB MI PRE ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_op_off v WF) as Rof. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rof, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 40); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  unfold U_DSL_FRAME_HDR_r2.
  (* prologue: add sp,-32 ; sd ra ; sd s0 ; sd s1 ; sd s2 *)
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
  (* mv s0,a0 ; and a0,a0,7 ; bnez -> trap *)
  zstep. zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
  (* ld a0 <- pc ; sd a0 -> op_off *)
  zstep. zstep.
  (* mv a0,s0 ; jal dsl_fetch : raw *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA (set_op_off v (mv_pc v))) by (vat_close; exact V) end. clear V.
  call (dsl_fetch_walk vA (set_op_off v (mv_pc v)) payload); [exact V1| exact PB| exact MI| apply fetch_pre_set_op_off; [exact PRE| lia]|].
  clear V1. vmcbn_in PC. vmcbn.
  destruct (hbyte_r2 (mv_prog_len v) payload (mv_pc v)) as [raw pc1] eqn:H1. cbn [fst snd] in PC |- *.
  pose proof (hbyte_range (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
  rename PC into V. clear POST. rename MI0 into MI.
  (* mv s1,a0 ; mv a0,s0 ; jal dsl_fetch : lenb *)
  zstep. zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v1 := vv) in V end.
  call (dsl_fetch_walk vA v1 payload); [exact V| exact PB| exact MI| |].
  { subst v1. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    split; [destruct A1; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v1. vmcbn_in PC. vmcbn.
  destruct (hbyte_r2 (mv_prog_len v) payload pc1) as [lenb pc2] eqn:H2. cbn [fst snd] in PC |- *.
  pose proof (hbyte_range (mv_prog_len v) payload pc1 ltac:(lia)) as [R2 P2]. rewrite H2 in R2, P2. cbn [fst snd] in R2, P2.
  rename PC into V. clear POST. rename MI0 into MI.
  (* li a1,255 ; bne a0,a1 -> +0x60 *)
  zstep. zstep.
  destruct (Z.eq_dec lenb 255) as [E255|N255].
  2: {
    br_t K1. clear K1.
    (* +0x60: ld a1 <- prog_len ; ld a2 <- pc ; sub ; bltu a3,a0 -> +0x74 *)
    vat_open V. zstep. zstep. zstep. zstep.
    destruct (Z.leb_spec lenb (mv_prog_len v - pc2)) as [LE|GT].
    - br_f K2. clear K2.
      (* add a1,a2,a0 ; sd a1 -> fe ; mv a0,s1 ; epilogue ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done. unfold dsl_frame_hdr_post_r2. do 4 eexists.
      assert (HR : hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) = raw).
      { unfold hdr_raw_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
        rewrite (proj2 (Z.eqb_neq lenb 255) N255). reflexivity. }
      assert (HP : hdr_post_vmc_r2 v payload = set_hdr v (mv_pc v) pc2 (pc2 + lenb)).
      { unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
        rewrite (proj2 (Z.eqb_neq lenb 255) N255). replace (lenb <=? mv_prog_len v - pc2) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
      rewrite HR, HP.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
      vat_close. exact V.
    - br_t K2. clear K2.
      (* sd a1 (prog_len) -> fe ; mv a0,s1 ; epilogue ; ret *)
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done. unfold dsl_frame_hdr_post_r2. do 4 eexists.
      assert (HR : hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) = raw).
      { unfold hdr_raw_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
        rewrite (proj2 (Z.eqb_neq lenb 255) N255). reflexivity. }
      assert (HP : hdr_post_vmc_r2 v payload = set_hdr v (mv_pc v) pc2 (mv_prog_len v)).
      { unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
        rewrite (proj2 (Z.eqb_neq lenb 255) N255). replace (lenb <=? mv_prog_len v - pc2) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
      rewrite HR, HP.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
      vat_close. exact V. }
  br_f K1. clear K1. subst lenb.
  (* mv a0,s0 ; jal dsl_fetch : lo *)
  zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v2 := vv) in V end.
  call (dsl_fetch_walk vA v2 payload); [exact V| exact PB| exact MI| |].
  { subst v2. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    split; [destruct A1; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v2. vmcbn_in PC. vmcbn.
  destruct (hbyte_r2 (mv_prog_len v) payload pc2) as [lo8 pc3] eqn:H3. cbn [fst snd] in PC |- *.
  pose proof (hbyte_range (mv_prog_len v) payload pc2 ltac:(lia)) as [R3 P3]. rewrite H3 in R3, P3. cbn [fst snd] in R3, P3.
  rename PC into V. clear POST. rename MI0 into MI.
  (* mv s2,a0 ; mv a0,s0 ; jal dsl_fetch : hi *)
  zstep. zstep. zstep.
  match type of V with VAT psegs _ _ ?vv => set (v3 := vv) in V end.
  call (dsl_fetch_walk vA v3 payload); [exact V| exact PB| exact MI| |].
  { subst v3. destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    split; [destruct A1; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. unfold VSIZE. repeat split; try assumption; lia. }
  clear V. subst v3. vmcbn_in PC. vmcbn.
  destruct (hbyte_r2 (mv_prog_len v) payload pc3) as [hi8 pc4] eqn:H4. cbn [fst snd] in PC |- *.
  pose proof (hbyte_range (mv_prog_len v) payload pc3 ltac:(lia)) as [R4 P4]. rewrite H4 in R4, P4. cbn [fst snd] in R4, P4.
  rename PC into V. clear POST. rename MI0 into MI.
  (* sllw a0,a0,8 ; or a0,a0,s2 *)
  zstep. zstep. rewrite (sllw8_or lo8 hi8) by lia.
  (* +0x60: ld a1 <- prog_len ; ld a2 <- pc ; sub ; bltu a3,a0 -> +0x74 *)
  vat_open V. zstep. zstep. zstep. zstep.
  destruct (Z.leb_spec (lo8 + 256 * hi8) (mv_prog_len v - pc4)) as [LE|GT].
  - br_f K2. clear K2.
    (* add a1,a2,a0 ; sd a1 -> fe ; mv a0,s1 ; epilogue ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. unfold dsl_frame_hdr_post_r2. do 4 eexists.
    assert (HR : hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) = raw).
    { unfold hdr_raw_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
      rewrite Z.eqb_refl. cbv beta iota zeta. rewrite H3. cbv beta iota zeta. rewrite H4. reflexivity. }
    assert (HP : hdr_post_vmc_r2 v payload = set_hdr v (mv_pc v) pc4 (pc4 + (lo8 + 256 * hi8))).
    { unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
      rewrite Z.eqb_refl. cbv beta iota zeta. rewrite H3. cbv beta iota zeta. rewrite H4. cbv beta iota zeta.
      replace (lo8 + 256 * hi8 <=? mv_prog_len v - pc4) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
    rewrite HR, HP.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
    vat_close. exact V.
  - br_t K2. clear K2.
    (* sd a1 (prog_len) -> fe ; mv a0,s1 ; epilogue ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. unfold dsl_frame_hdr_post_r2. do 4 eexists.
    assert (HR : hdr_raw_r2 (mv_prog_len v) payload (mv_pc v) = raw).
    { unfold hdr_raw_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
      rewrite Z.eqb_refl. cbv beta iota zeta. rewrite H3. cbv beta iota zeta. rewrite H4. reflexivity. }
    assert (HP : hdr_post_vmc_r2 v payload = set_hdr v (mv_pc v) pc4 (mv_prog_len v)).
    { unfold hdr_post_vmc_r2, hdr_pc_r2, hdr_fe_r2, frame_hdr_fun_r2. rewrite H1. cbv beta iota zeta. rewrite H2. cbv beta iota zeta.
      rewrite Z.eqb_refl. cbv beta iota zeta. rewrite H3. cbv beta iota zeta. rewrite H4. cbv beta iota zeta.
      replace (lo8 + 256 * hi8 <=? mv_prog_len v - pc4) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
    rewrite HR, HP.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
    vat_close. exact V.
Qed.
