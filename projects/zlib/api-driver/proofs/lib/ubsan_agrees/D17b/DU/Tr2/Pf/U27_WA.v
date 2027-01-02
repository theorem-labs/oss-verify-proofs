(*                       arm 27 (mutate) on r2 UBSAN (pin                     ), walk part A: the arm entry target_run+0x514
   through dsl_flag, dsl_u8 (the mode byte) and dsl_hget to the skip join target_run+0x2928 or the found continuation
   target_run+0x568. Route: the 11-15 plain D17b/DP/Sp/P_tr_M.v tr_M1 (w2 source) shape, with the r2 UBSan code (dsl_flag /
   dsl_u8 / dsl_hget out of line, as the 11-15 UBSan design called them), the r2 UBSan frame (Tr2/PSpFrame: V @504, the line
   band @264 as the arm's scratch, the scratch word @144) and the r2 UBSan loop registers. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hget.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** r2 UBSan cut points of arm 27 (symbol + offset) *)
Definition P27_SKIP : Z := (addr! (AddrU.f_target_run + 0x2928)).   (** the skip/ok join: reload block, then the accounting tail *)
Definition P27_C1 : Z := (addr! (AddrU.f_target_run + 0x568)).      (** found: src in s2, sn in a0 *)

(** ** pure pieces *)
Lemma set_bits_wf : forall v b nb, vmc_wf v -> 0 <= b < 2^32 -> 0 <= nb < 2^32 -> vmc_wf (set_bits v b nb).
Proof. intros v b nb WF HB HN. destruct WF; split; cbn; try assumption. Qed.
Lemma set_pc_wf : forall v x, vmc_wf v -> 0 <= x < 2^64 -> vmc_wf (set_pc v x).
Proof. intros v x WF HX. destruct WF; split; cbn; try assumption. Qed.

Lemma obyte_fst_range : forall fe payload pc, 0 <= fst (obyte fe payload pc) < 256.
Proof. intros fe payload pc. unfold obyte. destruct (pc <? fe); cbn [fst]; [apply zbyte_at_range| lia]. Qed.

(** dsl_flag at an empty reservoir (the arm's pre: nbits = 0): one byte, bit 0 returned, 7 bits left *)
Lemma flag_nb0 : forall v payload, mv_nbits v = 0 ->
  flag_val v payload = fst (obyte (mv_frame_end v) payload (mv_pc v)) mod 2
  /\ flag_vmc v payload = set_bits (set_pc v (snd (obyte (mv_frame_end v) payload (mv_pc v)))) (fst (obyte (mv_frame_end v) payload (mv_pc v)) / 2) 7.
Proof.
  intros v payload NB. unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite NB. cbn [Z.eqb].
  pose proof (obyte_fst_range (mv_frame_end v) payload (mv_pc v)) as R.
  split.
  - change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity.
  - rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma u8_pre_set : forall vA v payload pc' b nb, u8_pre vA v payload -> mv_pc v <= pc' <= mv_frame_end v -> 0 <= b < 2^32 -> 0 <= nb < 2^32 ->
  u8_pre vA (set_bits (set_pc v pc') b nb) payload.
Proof.
  intros vA v payload pc' b nb (WF & AL & VP & VB & PL & LE & FE & PP & SEP) PR BR NR.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
  split; [apply set_bits_wf; [apply set_pc_wf; [exact WF| lia]| exact BR| exact NR]|]. cbn. repeat split; try assumption; lia.
Qed.

(** [snez] then [+1] of the flag bit is the kind *)
Lemma kind_eq : forall b, Z.b2z (0 <? b mod 2) + 1 = b mod 2 + 1.
Proof. intros b. pose proof (Z.mod_pos_bound b 2 ltac:(lia)). destruct (Z.ltb_spec 0 (b mod 2)); cbn [Z.b2z]; lia. Qed.

(** the hit of the scan has the kind asked for *)
Lemma hget_scan_kind : forall hs t c kind e, hget_scan hs t c kind = Some e -> fst (fst e) = kind.
Proof.
  intros hs t c kind e. revert t. induction c as [|c IH]; intros t H; cbn [hget_scan] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|] eqn:E; [|discriminate].
  destruct (Z.eqb_spec k kind) as [EK|NK].
  - inversion H; subst. reflexivity.
  - eapply IH. exact H.
Qed.

(** after a [call]: drop the facts about the memories before it, name the fresh VAT / u8ro / stk / mem_inv facts *)
Ltac canon :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    repeat match goal with
    | H : VAT psegs ?m0 _ _ |- _ => tryif constr_eq m0 mx then fail else clear H
    | H : u8ro psegs ?m0 _ _ |- _ => tryif constr_eq m0 mx then fail else clear H
    | H : stk psegs ?m0 _ _ |- _ => tryif constr_eq m0 mx then fail else clear H
    | H : mem_inv psegs ?m0 |- _ => tryif constr_eq m0 mx then fail else clear H
    end;
    try (lazymatch goal with H : VAT psegs mx _ _ |- _ => rename H into Vc end);
    try (lazymatch goal with H : u8ro psegs mx _ _ |- _ => rename H into PBc end);
    try (lazymatch goal with H : stk psegs mx _ _ |- _ => rename H into STc end);
    try (lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MIc end)
  end.

Section WA.
  Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.   (* site du/dsl_flag_spec_r2.v (         ; 11-15 pkg D17b/DU/Sp/H_flag.v:65) *)

  (** the footprint of part A *)
  Definition WA1 (SPF : Z) : list (Z * Z) :=
    [(SPF + 504 + 16, SPF + 504 + 24); (SPF + 504 + 576, SPF + 504 + 584); (SPF - 32, SPF); (SPF + 144, SPF + 152); (SPF + 264, SPF + 272)].

  Lemma tr_A1 : forall (Q : machine_state -> Prop) (SPF lo : Z) (v : vmc) (payload : list byte) (w144 w264 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
    0 <= lo -> lo + 32 <= SPF -> SPF + 1312 <= 2^64 ->
    VAT psegs m (SPF + 504) v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre (SPF + 504) v payload -> flag_ok v ->
    mv_nbits v = 0 -> stk psegs m lo SPF -> mv_prog v + mv_prog_len v <= lo ->
    rw_cells psegs m (SPF + 144) [C8 w144] -> rw_cells psegs m (SPF + 264) [C8 w264] ->
    let o0 := obyte (mv_frame_end v) payload (mv_pc v) in
    let kf := fst o0 mod 2 in let kind := kf + 1 in
    let v1 := set_bits (set_pc v (snd o0)) (fst o0 / 2) 7 in
    let o1 := obyte (mv_frame_end v) payload (snd o0) in
    let v2 := set_pc v1 (snd o1) in
    let r := hget_res v2 payload kind in
    let v3 := set_pc v2 (u8_pc v2) in
    (* SKIP: no live handle of the kind, or a null / empty one *)
    (forall (m' : word -> option byte) (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y27 : word),
       (r = None \/ exists k p n, r = Some (k, p, n) /\ (p = 0 \/ n = 0)) ->
       VAT psegs m' (SPF + 504) v3 -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' -> stk psegs m' lo SPF ->
       rw_cells psegs m' (SPF + 144) [C8 x21] -> (exists w, rw_cells psegs m' (SPF + 264) [C8 w]) ->
       munch (WA1 SPF) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR y1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
                            (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 2) y27 x28 x29 x30 x31)
                       F (Z_to_bv 64 P27_SKIP) fc None m' (seg_rom psegs))) ->
    (* found: src p <> 0 and sn <> 0 *)
    (forall (m' : word -> option byte) (k p n : Z) (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y23 y24 : word),
       r = Some (k, p, n) -> k = kind -> 0 < p < 2^64 -> 0 < n < 2^64 ->
       VAT psegs m' (SPF + 504) v3 -> u8ro psegs m' (mv_prog v) payload -> mem_inv psegs m' -> stk psegs m' lo SPF ->
       rw_cells psegs m' (SPF + 144) [C8 x21] -> rw_cells psegs m' (SPF + 264) [C8 (Z_to_bv 64 n)] ->
       munch (WA1 SPF) m m' -> wmono psegs m m' ->
       evt psegs Q (MS (mkR y1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 (fst o1)) y9 (Z_to_bv 64 n) y11 y12 y13 y14 y15 y16 y17
                            (Z_to_bv 64 p) y19 (Z_to_bv 64 kf) y21 y22 y23 y24
                            (Z_to_bv 64 (SPF + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 kind) x28 x29 x30 x31)
                       F (Z_to_bv 64 P27_C1) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
                         (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SPF + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS)
                         (Z_to_bv 64 (SPF + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
                    F (Z_to_bv 64 (P_ARM_ENTRY 27)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros LO0 LOS SPB V PB MI PRE FOK NB0 ST SEP C144 C264. cbv zeta. intros KS KC.
    change (P_ARM_ENTRY 27) with (addr! (AddrU.f_target_run + 0x514)).
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEPV). unfold VSIZE in *.
    pose proof (wf_h v WF) as WFH.
    pose proof (munch_refl (WA1 SPF) m) as MU. unfold WA1 in MU, KS, KC.
    pose proof (wmono_refl psegs m) as WM.
    vat_open V.
    unfold P_VH_OFF, P_VH_END, P_FNV_BASIS, PDSL_STATICS, P27_SKIP, P27_C1 in *.
    (* sd s5,144(sp) ; add a0,sp,504 ; jal dsl_flag *)
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V0 : VAT psegs mx (SPF + 504) v) by (vat_close; exact V) end.
    call (dsl_flag_spec_r2 SPF (SPF + 504) v payload lo); [exact V0| exact PB| exact MI| exact PRE| exact FOK| exact ST| lia| lia| lia|].
    canon.
    destruct (flag_nb0 v payload NB0) as [EFV EFM]. rewrite EFV in *. rewrite EFM in Vc.
    pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) PCFE) as [B0R P1R].
    destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [b0 pc1] eqn:OB1. cbn [fst snd] in *.
    assert (PRE1 : u8_pre (SPF + 504) (set_bits (set_pc v pc1) (b0 / 2) 7) payload) by (apply u8_pre_set; [exact PRE| lia| lia| lia]).
    (* mv s4,a0 ; snez s11,a0 ; addi s11,s11,1 ; addi a0,sp,504 ; jal dsl_u8 *)
    zstep. zstep. zstep. zstep. zstep.
    rewrite kind_eq.
    call (dsl_u8_spec (SPF + 504) (set_bits (set_pc v pc1) (b0 / 2) 7) payload); [exact Vc| exact PBc| exact MIc| exact PRE1|].
    canon.
    pose proof (u8_pre_next _ _ _ PRE1) as PRE2.
    rewrite (u8_val_obyte _ payload), (u8_pc_obyte _ payload) in *. vmcbn_in Vc. vmcbn_in PBc. vmcbn_in PRE2. vmcbn.
    pose proof (obyte_range (mv_frame_end v) payload pc1 ltac:(lia)) as [B1R P2R].
    destruct (obyte (mv_frame_end v) payload pc1) as [b1 pc2] eqn:OB2. cbn [fst snd] in *.
    vat_open Vc.
    (* mv s0,a0 ; sd zero,264(sp) ; addi a0,sp,504 ; addi a2,sp,264 ; mv a1,s11 ; jal dsl_hget *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (Z.mod_pos_bound b0 2 ltac:(lia)) as KFR.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (V2 : VAT psegs mx (SPF + 504) (set_pc (set_bits (set_pc v pc1) (b0 / 2) 7) pc2)) by (vat_close; exact Vc) end.
    call (dsl_hget_spec SPF (SPF + 504) (SPF + 264) (Z_to_bv 64 0) (set_pc (set_bits (set_pc v pc1) (b0 / 2) 7) pc2) payload (b0 mod 2 + 1) lo);
      [exact V2| exact PBc| exact MIc| exact PRE2| lia| exact C264| lia| lia| lia| cbn; lia| exact STc| lia| lia| cbn; lia|].
    canon.
    lazymatch goal with H : rw_cells psegs _ (SPF + 264) [C8 (hget_n _ _)] |- _ => rename H into C264h end.
    try lazymatch goal with H : u8ro psegs _ (mv_prog (set_pc _ _)) _ |- _ => clear H end.
    set (v2 := set_pc (set_bits (set_pc v pc1) (b0 / 2) 7) pc2) in *.
    assert (WFH2 : Forall h_wf (mv_h v2)) by (subst v2; vmcbn; exact WFH).
    unfold hget_res in *.
    destruct (hget_scan (mv_h v2) (u8_val v2 payload) 16 (b0 mod 2 + 1)) as [[[k p] n]|] eqn:HR; cbn [hget_p hget_n] in *.
    - (* a live slot of the kind *)
      pose proof (hget_scan_wf _ _ _ _ _ WFH2 HR) as (Wk & Wp & Wn). pose proof (hget_scan_kind _ _ _ _ _ HR) as EK.
      cbn [fst] in EK. unfold zi31, zu64 in Wk, Wp, Wn.
      (* li s10,2 ; bnez a0 *)
      zstep. zstep.
      destruct (Z.eq_dec p 0) as [P0|PNZ].
      + br_f K. clear K. (* j skip *) zstep.
        eapply KS; [right; exists k, p, n; split; [reflexivity| left; exact P0]| exact Vc| exact PBc| exact MIc| exact STc| exact C144| eexists; exact C264h| exact MU| exact WM].
      + br_t K. clear K. (* mv s2,a0 ; ld a0,264(sp) ; bnez a0 *)
        zstep. zstep. zstep.
        destruct (Z.eq_dec n 0) as [N0|NNZ].
        * br_f K. clear K. (* j skip *) zstep.
          eapply KS; [right; exists k, p, n; split; [reflexivity| right; exact N0]| exact Vc| exact PBc| exact MIc| exact STc| exact C144| eexists; exact C264h| exact MU| exact WM].
        * br_t K. clear K.
          eapply KC; [reflexivity| exact EK| lia| lia| exact Vc| exact PBc| exact MIc| exact STc| exact C144| exact C264h| exact MU| exact WM].
    - (* none: li s10,2 ; bnez a0 (no) ; j skip *)
      zstep. zstep. br_f K. clear K. zstep.
      eapply KS; [left; reflexivity| exact Vc| exact PBc| exact MIc| exact STc| exact C144| eexists; exact C264h| exact MU| exact WM].
  Qed.
End WA.
